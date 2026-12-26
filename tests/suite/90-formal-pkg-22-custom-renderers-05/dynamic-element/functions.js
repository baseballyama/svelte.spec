import { on } from 'svelte/events';

/** The calls of handlers. */
export const log = [];
export const THIS = { name: 'this' };
export const ARGS = [{ type: 'any' }, 2, 'three', null, undefined, [6]];

const user = (run, tear) => (element) => {
	const offs = run(element);
	const teardown = () => tear.forEach((i) => offs[i]());
	// a function for an attachment, an object with `destroy` for an action
	return Object.assign(teardown, { destroy: teardown });
};
const handler = (n) =>
	function (...args) {
		log.push([n, this, args]);
	};

/** The functions of the program by their number: handlers, and from 10 on actions and attachments. */
export const F = [];
for (let n = 0; n < 10; n++) F.push(handler(n));
F.push(
	user((element) => {
		const off0 = on(element, "ping", F[0], { capture: true });
		return [off0];
	}, [0])
);
F.push(
	user((element) => {
		const off0 = on(element, "ping", F[1], { once: 1 });
		const off1 = on(element, "Pong", F[2], { capture: false, passive: true });
		return [off0, off1];
	}, [1,0])
);
F.push(
	user((element) => {
		const off0 = on(element, "a", F[0]);
		off0();
		const off1 = on(element, "a", F[3], {});
		const off2 = on(element, "b", F[1], { capture: true });
		return [off0, off1, off2];
	}, [2])
);
F.push(
	user((element) => {
		const off0 = on(element, "ping", F[2], {});
		return [off0];
	}, [])
);
