import { F } from './functions.js';

/**
 * Programs as lists of turns: code, or a run of an effect; the listener calls that it makes,
 * `[renderer, op, element, type, options, listener]`; and the listeners after it with their handlers.
 */
export const programs = [
	[
		{ code: [["under", "a", [['on', 0, "ping", F[0]], ["under", "b", [['on', 0, "ping", F[1], { capture: true }], ['effect', [['off', 1], ['on', 1, "Pong", F[2], {}]]]]], ['on', 1, "x", F[3], { once: true }], ['off', 0], ['effect', [['on', 2, "y", F[0]], ["under", "b", [['on', 2, "z", F[1]], ['effect', [['on', 0, "late", F[2]]]]]]]], ["child", "dom", [['effect', [["under", "a", [['on', 1, "in-dom-effect", F[3]]]]]], ["under", "b", [['on', 1, "in-dom", F[2]]]]]]]]], calls: [[0, "add", 0, "ping", undefined, 0], [1, "add", 0, "ping", { capture: true }, 1], [0, "add", 1, "x", { once: true }, 2], [0, "remove", 0, "ping", undefined, 0], [1, "add", 1, "in-dom", undefined, 3]], attached: [[1, 1], [2, 3], [3, 2]] },
		{ effect: 1, calls: [[0, "add", 2, "y", undefined, 4], [1, "add", 2, "z", undefined, 5]], attached: [[1, 1], [2, 3], [3, 2], [4, 0], [5, 1]] },
		{ effect: 2, calls: [[0, "add", 1, "in-dom-effect", undefined, 6]], attached: [[1, 1], [2, 3], [3, 2], [4, 0], [5, 1], [6, 3]] },
		{ effect: 0, calls: [[1, "remove", 0, "ping", { capture: true }, 1], [1, "add", 1, "Pong", {}, 7]], attached: [[2, 3], [3, 2], [4, 0], [5, 1], [6, 3], [7, 2]] },
		{ code: [["under", "b", [['on', 2, "again", F[0], { passive: true }], ["child", "a", [['on', 2, "child", F[1]], ['effect', [['off', 2]]], ["child", "b", [['on', 0, "grandchild", F[2]]]]]]]]], calls: [[1, "add", 2, "again", { passive: true }, 8], [0, "add", 2, "child", undefined, 9], [1, "add", 0, "grandchild", undefined, 10]], attached: [[2, 3], [3, 2], [4, 0], [5, 1], [6, 3], [7, 2], [8, 0], [9, 1], [10, 2]] },
		{ effect: 4, calls: [[0, "remove", 1, "x", { once: true }, 2]], attached: [[3, 2], [4, 0], [5, 1], [6, 3], [7, 2], [8, 0], [9, 1], [10, 2]] },
		{ effect: 3, calls: [[1, "add", 0, "late", undefined, 11]], attached: [[3, 2], [4, 0], [5, 1], [6, 3], [7, 2], [8, 0], [9, 1], [10, 2], [11, 2]] }
	]
];
