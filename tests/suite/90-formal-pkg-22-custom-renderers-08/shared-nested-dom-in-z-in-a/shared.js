import { make, observed, append, view, mount, unmount, checkReads } from './record.js';

/** The shared containers, and which one each guest gets; another guest gets a new container. */
let boxes = [];
let named = new Map();

const createNode = (host) => (host ? host.createElement('link') : document.createElement('link'));
const createBox = (guest) => (guest ? guest.createFragment() : document.createElement('div'));

function connect(host, guest) {
	return { node: createNode(host), container: named.has(guest) ? boxes[named.get(guest)] : createBox(guest) };
}
function renderer() {
	const base = make();
	const it = observed(base);
	base.embed = ({ host }) => connect(host, it);
	base.host = ({ guest }) => connect(it, guest);
	return it;
}
export const a = renderer();
export const z = renderer();
const renderers = { dom: null, a, z };

let target;
let seen;
const snapshot = () => ({ target: view(target), boxes: boxes.map((box) => view(box)) });
/** Called by a user effect. */
export const see = () => void (seen = snapshot());

/** Mounts a component, and compares what code sees after the first microtask, and what a user effect sees in each update. */
export async function run(assert, flushSync, Component, { host, guests, set }, steps, listed) {
	boxes = guests.map((guest) => createBox(renderers[guest]));
	named = new Map(guests.map((guest, i) => [renderers[guest], i]));
	const renderer = renderers[host];
	target = renderer ? renderer.createFragment() : document.createElement('main');
	const app = mount(Component, { target, ...(renderer && { renderer }) });
	await null;
	const compare = (actual, expected, what) => {
		actual.boxes = actual.boxes.map((box, i) => (expected.boxes[i] ? box : null));
		assert.deepEqual(actual, expected, what);
	};
	compare(snapshot(), steps[0].view, 'after the first microtask');
	flushSync();
	for (const { values, view: expected } of steps.slice(1)) {
		seen = undefined;
		set(values);
		flushSync();
		compare(seen, expected, 'a user effect after ' + JSON.stringify(values));
		compare(snapshot(), expected, 'after ' + JSON.stringify(values));
	}
	unmount(app);
	flushSync();
	assert.deepEqual(snapshot(), { target: [], boxes: boxes.map(() => []) }, 'after unmount');
	checkReads(assert, listed);
}
