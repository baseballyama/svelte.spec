import { make, observed, append, mount, unmount, checkReads } from './record.js';

/** The elements by their keys, and the labels of the handlers that were called. */
const elements = {};
let calls = [];

/** An action: registers an element with its key. */
export const key = (node, k) => void (elements[k] = node);
/** An event handler with a label. */
export const hit = (label, stop) => (event) => {
	calls.push(label);
	if (stop) event.stopPropagation();
};

/** A renderer whose container for DOM content has the key `k`. */
export function renderer(k) {
	const base = make();
	base.embed = () => ({ node: document.createElement('canvas'), container: base.createFragment() });
	base.host = () => ({ node: base.createElement('canvas'), container: (elements[k] = document.createElement('div')) });
	return observed(base);
}

const find = (target) => ({ window, document, body: document.body })[target] ?? elements[target];

export function run(assert, flushSync, Component, renderer, set, steps, listed) {
	let root = document.body.appendChild(document.createElement('div'));
	const user = [];
	const app = mount(Component, renderer ? { renderer, target: renderer.createFragment() } : { target: root });
	flushSync();
	for (const [name, ...step] of steps) {
		if (name === 'on') {
			const args = [step[1], hit(step[3]), step[2]];
			find(step[0]).addEventListener(...args);
			user.push(() => find(step[0]).removeEventListener(...args));
		} else if (name === 'connect') find(step[1]).append(elements[step[0]]);
		else if (name === 'disconnect') elements[step[0]].remove();
		else if (name === 'set') {
			set(...step);
			flushSync();
		} else if (name === 'fire') {
			calls = [];
			find(step[0]).dispatchEvent(new Event(step[1], { bubbles: step[2] }));
			assert.deepEqual(calls, step[3], step[1] + ' on ' + step[0]);
		}
	}
	unmount(app);
	flushSync();
	for (const off of user) off();
	root.remove();
	checkReads(assert, listed);
}
