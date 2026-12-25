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
	b6;
	b7;
	b8;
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

export const t1_0 = directive(1, {"ref":{"code":[["bread",1],["der",0]]},"params":{},"fn":{"code":[]},"delay":10,"duration":40});
export const h1 = handler(1, [["read",4]]);
export const h2 = handler(2, [["owner"],["track"]]);
export const t2_0 = directive(2, {"ref":{"code":[["track"],["read",5]]},"params":{"code":[["read",5],["read",5]]},"fn":{"code":[["bread",2],["read",5]]},"delay":0,"duration":0});
export const h3 = handler(3, []);
export const h4 = handler(4, [["read",4],["read",4]]);
export const h5 = handler(5, [["track"],["owner"]]);
export const t3_0 = directive(3, {"ref":{"code":[]},"params":{},"fn":{"code":[["track"]],"throws":6},"delay":10,"duration":40});
export const h6 = handler(6, [["track"]]);
export const h7 = handler(7, [["bread",2]]);
export const h8 = handler(8, []);
export const t4_0 = directive(4, {"ref":{"code":[["read",5]]},"params":{"code":[["track"]]},"fn":{"code":[["owner"]]},"delay":10,"duration":40});
export const t4_1 = directive(4, {"ref":{"code":[]},"params":{"code":[]},"fn":{"code":[["read",5],["read",4]],"throws":6},"delay":0,"duration":0});
export const h9 = handler(9, []);
export const h10 = handler(10, [["track"]]);
export const t5_0 = directive(5, {"ref":{"code":[["track"],["bread",4]]},"params":{},"fn":{"code":[]},"delay":0,"duration":0});
export const t5_1 = directive(5, {"ref":{"code":[["owner"]]},"params":{},"fn":{"code":[]},"delay":10,"duration":40});
export const h11 = handler(11, [["track"],["der",0]]);
export const h12 = handler(12, [["bread",4],["read",4]]);
export const h13 = handler(13, []);
export const t8_0 = directive(8, {"ref":{"code":[["owner"],["owner"]]},"params":{"code":[["read",4],["owner"]]},"fn":{"code":[["owner"]]},"delay":0,"duration":0});
export const h19 = handler(19, [["track"],["owner"]]);
export const h20 = handler(20, []);
export const h21 = handler(21, [["read",4],["der",0]]);
export const t9_0 = directive(9, {"ref":{"code":[]},"params":{"code":[]},"fn":{"code":[]},"delay":0,"duration":0});
export const h22 = handler(22, [["track"]]);
export const h23 = handler(23, [["der",0]]);
export const t10_0 = directive(10, {"ref":{"code":[["read",5],["bread",7]]},"params":{},"fn":{"code":[["read",5]]},"delay":0,"duration":0});
export const h24 = handler(24, [["owner"],["bread",7]]);
export const h25 = handler(25, [["owner"],["track"]]);
export const t11_0 = directive(11, {"ref":{"code":[["der",0],["der",0]],"throws":6},"params":{"code":[["track"]]},"fn":{"code":[["owner"],["track"]]},"delay":0,"duration":0});
export const h26 = handler(26, []);
export const h27 = handler(27, [["read",5]]);
export const h28 = handler(28, [["bread",0],["bread",6]]);
export const t12_0 = directive(12, {"ref":{"code":[],"throws":6},"params":{},"fn":{"code":[]},"delay":0,"duration":0});
export const h29 = handler(29, [["owner"]]);
export const h30 = handler(30, [["owner"],["read",4]]);
export const h31 = handler(31, [["read",4]]);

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
