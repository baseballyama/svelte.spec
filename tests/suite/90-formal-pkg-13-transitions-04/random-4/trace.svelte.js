/** The state variables, the deriveds and the variables of `bind:this` (not reactive: see sec-annex-f-bind-this-outro). */
class State {
	v0 = $state.raw([]);
	v1 = $state.raw([1]);
	v2 = $state.raw([1]);
	v3 = $state.raw([1,2]);
	v4 = $state.raw([4]);
	v5 = $state.raw([5]);
	v6 = $state.raw([]);
	d0 = $derived(this.v4.length + this.v5.length);
	b0;
	b1;
	b2;
	b3;
	b4;
	b5;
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

export const t1_0 = directive(1, {"ref":{"code":[]},"params":{"code":[["read",4],["der",0]],"throws":6},"fn":{"code":[["track"],["owner"]]},"delay":10,"duration":40});
export const t1_1 = directive(1, {"ref":{"code":[]},"params":{},"fn":{"code":[["track"]]},"delay":10,"duration":40});
export const h1 = handler(1, [["bread",0]]);
export const h2 = handler(2, []);
export const h3 = handler(3, [["read",4],["read",5]]);
export const t2_0 = directive(2, {"ref":{"code":[["bread",0]],"throws":6},"params":{"code":[["der",0]]},"fn":{"code":[["owner"]]},"delay":0,"duration":0});
export const h4 = handler(4, [["read",5],["owner"]]);
export const h5 = handler(5, [["read",5]]);
export const h6 = handler(6, [["track"],["read",4]]);
export const t3_0 = directive(3, {"ref":{"code":[["bread",2]]},"params":{"code":[["track"],["bread",1]]},"fn":{"code":[["read",5]]},"delay":0,"duration":0});
export const t3_1 = directive(3, {"ref":{"code":[["read",4],["der",0]]},"params":{},"fn":{"code":[]},"delay":10,"duration":40});
export const h7 = handler(7, []);
export const h8 = handler(8, [["read",5]]);
export const h9 = handler(9, [["owner"]]);
export const t4_0 = directive(4, {"ref":{"code":[["bread",2],["track"]]},"params":{},"fn":{"code":[["read",5],["read",5]],"throws":6},"delay":0,"duration":0});
export const h10 = handler(10, [["der",0]]);
export const h11 = handler(11, []);
export const h12 = handler(12, [["track"],["bread",3]]);
export const t5_0 = directive(5, {"ref":{"code":[["bread",3]]},"params":{"code":[["read",4]]},"fn":{"code":[["read",5],["owner"]]},"delay":10,"duration":40});
export const h13 = handler(13, [["read",4],["track"]]);
export const h14 = handler(14, []);
export const h15 = handler(15, [["read",5],["der",0]]);
export const t6_0 = directive(6, {"ref":{"code":[]},"params":{"code":[]},"fn":{"code":[["owner"]]},"delay":0,"duration":0});
export const h16 = handler(16, [["track"],["read",4]]);
export const h17 = handler(17, [["track"]]);
export const h18 = handler(18, []);
export const t7_0 = directive(7, {"ref":{"code":[]},"params":{"code":[],"throws":6},"fn":{"code":[["bread",2],["read",4]]},"delay":0,"duration":0});
export const t7_1 = directive(7, {"ref":{"code":[["track"]]},"params":{"code":[["bread",0],["bread",3]]},"fn":{"code":[]},"delay":0,"duration":0});
export const h19 = handler(19, []);
export const h20 = handler(20, [["bread",1]]);
export const t8_0 = directive(8, {"ref":{"code":[["der",0],["read",5]]},"params":{"code":[]},"fn":{"code":[["track"],["bread",5]]},"delay":10,"duration":40});
export const h21 = handler(21, [["der",0],["track"]]);
export const h22 = handler(22, []);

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
