/** The state variables, the deriveds and the variables of `bind:this` (not reactive: see sec-annex-f-bind-this-outro). */
class State {
	v0 = $state.raw([1]);
	v1 = $state.raw([1]);
	v2 = $state.raw([2]);
	v3 = $state.raw([3]);
	v4 = $state.raw([1]);
	d0 = $derived(this.v1.length + this.v2.length);
	d1 = $derived(this.v2.length + this.v3.length);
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

export const t1_0 = directive(1, {"ref":{"code":[["read",1],["der",0],["track"],["owner"]]},"params":{"code":[["read",1],["der",0],["track"],["owner"]]},"fn":{"code":[["read",1],["der",0],["track"],["owner"]]},"delay":0,"duration":0});
export const h0 = handler(0, [["read",3],["der",1],["track"],["owner"]]);
export const h1 = handler(1, [["read",3],["der",1],["track"],["owner"]]);
export const h2 = handler(2, [["read",3],["der",1],["track"],["owner"]]);
export const h3 = handler(3, [["read",3],["der",1],["track"],["owner"]]);
export const h20 = handler(20, [["read",2],["der",1],["track"],["owner"]]);
export const h21 = handler(21, [["read",2],["der",1],["track"],["owner"]]);
export const h22 = handler(22, [["read",2],["der",1],["track"],["owner"]]);
export const h23 = handler(23, [["read",2],["der",1],["track"],["owner"]]);
export const t2_0 = directive(2, {"ref":{"code":[["read",1],["track"],["owner"]]},"params":{"code":[["read",1],["track"],["owner"]]},"fn":{"code":[["read",1],["track"],["owner"]]},"delay":10,"duration":40});
export const t2_1 = directive(2, {"ref":{"code":[["read",2],["track"],["owner"]]},"params":{"code":[["read",2],["track"],["owner"]]},"fn":{"code":[["read",2],["track"],["owner"]]},"delay":10,"duration":40});
export const h10 = handler(10, [["read",2],["track"],["owner"]]);
export const h11 = handler(11, [["read",2],["track"],["owner"]]);
export const h12 = handler(12, [["read",2],["track"],["owner"]]);
export const h13 = handler(13, [["read",2],["track"],["owner"]]);

/** @type {Record<number, (e: any) => void>} */
const added = {  };

/** Writes state variables. @param {[number, number[]][]} values */
export const write = (values) => {
	for (const [n, v] of values) g['v' + n] = v;
};

/** Adds a listener and returns a function that removes it. @param {EventTarget} target @param {string} type @param {boolean} capture @param {number} id */
export const listen = (target, type, capture, id) => {
	target.addEventListener(type, added[id], capture);
	return () => target.removeEventListener(type, added[id], capture);
};
