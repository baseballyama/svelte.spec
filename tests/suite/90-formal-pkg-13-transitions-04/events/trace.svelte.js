/** The state variables, the deriveds and the variables of `bind:this` (not reactive: see sec-annex-f-bind-this-outro). */
class State {
	v0 = $state.raw([]);
	v1 = $state.raw([9]);
}
/** @type {any} */
export const g = new State();

/** The tag of a `<svelte:element>` for the first number of its variable. */
export const tags = [, 'p', 'section', 'span'];

/** Whether `$effect` creates an effect: it throws when there is no active effect. */
function owned() {
	try {
		$effect(() => {});
		return true;
	} catch {
		return false;
	}
}

/** Runs user code and logs what it observes. @param {string} who @param {any[][]} code */
export function run(who, code) {
	for (const [kind, n] of code) {
		if (kind === 'read') console.log(`${who} read ${n} ${JSON.stringify(g['v' + n])}`);
		else if (kind === 'der') console.log(`${who} der ${n} [${g['d' + n]}]`);
		else if (kind === 'bread') console.log(`${who} bread ${n} ${g['b' + n]?.id ?? null}`);
		else if (kind === 'track') console.log(`${who} track ${$effect.tracking()}`);
		else console.log(`${who} owner ${owned()}`);
	}
	return '';
}

/** Reads the variable of a block. @param {number} n */
export const look = (n) => {
	run('effect', [['read', n]]);
	return g['v' + n];
};

/** One evaluation of a transition directive. @param {number} id @param {number} n @param {any} part */
function part(id, n, { code = [], throws }) {
	run(`trans e${id} ${n}`, code);
	if (throws === true || (throws !== undefined && g['v' + throws].length > 0)) throw new Error('thrown by a transition');
}

/** A transition directive: the function reference, the parameters expression, and the function. @param {number} id @param {any} d */
const directive = (id, d) => ({
	get fn() {
		part(id, 0, d.ref);
		return () => {
			part(id, 2, d.fn);
			return { delay: d.delay, duration: d.duration };
		};
	},
	get params() {
		part(id, 1, d.params);
		return {};
	}
});

/** @param {any} node */
const name = (node) => (node === document ? 'document' : node.id);

/** @param {number} id @param {any[][]} code */
const handler = (id, code) => (/** @type {any} */ e) => {
	console.log(`event ${e.type} ${name(e.target)} h${id} ${name(e.currentTarget)} ${e instanceof CustomEvent} ${e.bubbles} ${e.cancelable} ${e.composed} ${e.detail}`);
	run(`handler h${id} ${name(e.currentTarget)}`, code);
};

/** An attachment that adds listeners. @param {[string, boolean, (e: any) => void][]} list */
export const listeners = (list) => (/** @type {Element} */ node) => {
	for (const [type, capture, h] of list) node.addEventListener(type, h, capture);
};

export const h10 = handler(10, []);
export const h20 = handler(20, [["read",1],["track"]]);
export const h11 = handler(11, []);
export const h21 = handler(21, [["read",1],["track"]]);
export const h12 = handler(12, []);
export const h22 = handler(22, [["read",1],["track"]]);
export const h13 = handler(13, []);
export const h23 = handler(23, [["read",1],["track"]]);
export const h30 = handler(30, []);
export const h31 = handler(31, []);
export const h32 = handler(32, []);
export const h33 = handler(33, []);
export const t2_0 = directive(2, {"ref":{},"params":{},"fn":{},"delay":10,"duration":40});
export const h40 = handler(40, [["read",1],["track"]]);
export const h50 = handler(50, []);
export const h41 = handler(41, [["read",1],["track"]]);
export const h51 = handler(51, []);
export const h42 = handler(42, [["read",1],["track"]]);
export const h52 = handler(52, []);
export const h43 = handler(43, [["read",1],["track"]]);
export const h53 = handler(53, []);
export const h60 = handler(60, [["track"]]);
export const h70 = handler(70, []);
export const h61 = handler(61, [["track"]]);
export const h71 = handler(71, []);
export const h62 = handler(62, [["track"]]);
export const h72 = handler(72, []);
export const h63 = handler(63, [["track"]]);
export const h73 = handler(73, []);
export const t3_0 = directive(3, {"ref":{},"params":{},"fn":{},"delay":0,"duration":0});
export const h80 = handler(80, [["read",1],["track"],["owner"]]);
export const h81 = handler(81, [["read",1],["track"],["owner"]]);
export const h82 = handler(82, [["read",1],["track"],["owner"]]);
export const h83 = handler(83, [["read",1],["track"],["owner"]]);
export const h90 = handler(90, []);
export const h100 = handler(100, []);
export const h91 = handler(91, []);
export const h101 = handler(101, []);
export const h92 = handler(92, []);
export const h102 = handler(102, []);
export const h93 = handler(93, []);
export const h103 = handler(103, []);
export const h110 = handler(110, [["read",1],["track"]]);
export const h111 = handler(111, []);

/** @type {Record<number, (e: any) => void>} */
const added = { 90: h90, 100: h100, 91: h91, 101: h101, 92: h92, 102: h102, 93: h93, 103: h103, 110: h110, 111: h111 };

/** Writes state variables. @param {[number, number[]][]} values */
export const write = (values) => {
	for (const [n, v] of values) g['v' + n] = v;
};

/** Adds a listener and returns a function that removes it. @param {EventTarget} target @param {string} type @param {boolean} capture @param {number} id */
export const listen = (target, type, capture, id) => {
	target.addEventListener(type, added[id], capture);
	return () => target.removeEventListener(type, added[id], capture);
};
