import * as easing from 'svelte/easing';

/** @param {string} line */
const log = (line) => console.log(line);

/** The configurations. @type {any[]} */
const configs = [
	undefined,
	null,
	{  },
	{ delay: undefined, duration: undefined },
	{ css: (/** @type {number} */ t) => `opacity: ${t}` },
	{ delay: 50, duration: undefined },
	{ duration: 60 },
	{ delay: 20, duration: 40, css: (/** @type {number} */ t) => `opacity: ${t}` }
];

/** The objects that transition functions got as second argument. */
const seen = new Set();

/** @param {any} p */
function show(p) {
	if (typeof p !== 'object' || p === null || Array.isArray(p)) return p === undefined ? 'undefined' : JSON.stringify(p);
	const text = (seen.has(p) ? 'old' : 'new') + ' ' + JSON.stringify(p) + (Object.getPrototypeOf(p) === Object.prototype ? '' : ' of another class');
	seen.add(p);
	p.used = true;
	return text;
}

/**
 * The transition function `f`: what it returns for each number (the first result for any other value).
 * @param {number} f @param {any[]} results
 */
const make = (f, results) =>
	/** @param {any[]} args */
	(...args) => {
		const [node, p, options] = args;
		log(`call ${node.id} f${f} ${args.length} ${show(p)} ${JSON.stringify(options)} ${node.isConnected}`);
		const r = (typeof p === 'number' ? results[p] : undefined) ?? results[0];
		if (r === 'throw') throw new Error('thrown by the transition function');
		if (typeof r === 'number') return configs[r];
		return (/** @type {any[]} */ ...args) => {
			log(`deferred ${node.id} ${args.length} ${JSON.stringify(args[0])}`);
			return configs[r[args[0].direction]];
		};
	};

export const f0 = make(0, [0,1,2,3,4,5,6,7]);
export const f1 = make(1, [{"in":0,"out":7},{"in":1,"out":6},{"in":2,"out":5},{"in":3,"out":4},{"in":4,"out":3},{"in":5,"out":2},{"in":6,"out":1},{"in":7,"out":0}]);

/** @param {Event} e */
export const event = (e) => log(`event ${/** @type {Element} */ (e.currentTarget).id} ${performance.now()} ${e.type}`);
