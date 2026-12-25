/** The state variables, the deriveds and the variables of `bind:this` (not reactive: see sec-annex-f-bind-this-outro). */
class State {
	v0 = $state.raw([]);
	v1 = $state.raw([1]);
	v2 = $state.raw([1,2]);
	v3 = $state.raw([1]);
	v4 = $state.raw([1]);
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

export const t1_0 = directive(1, {"ref":{"code":[["bread",0]]},"params":{"code":[["bread",0]]},"fn":{"code":[["bread",0]]},"delay":0,"duration":0});
export const t2_0 = directive(2, {"ref":{"code":[["bread",1],["bread",0]]},"params":{"code":[["bread",1],["bread",0]]},"fn":{"code":[["bread",1],["bread",0]]},"delay":10,"duration":40});
export const t3_0 = directive(3, {"ref":{"code":[["bread",2],["bread",3]]},"params":{"code":[["bread",2],["bread",3]]},"fn":{"code":[["bread",2],["bread",3]]},"delay":0,"duration":0});
export const t4_0 = directive(4, {"ref":{"code":[["bread",3]]},"params":{"code":[["bread",3]]},"fn":{"code":[["bread",3]]},"delay":0,"duration":0});
export const t4_1 = directive(4, {"ref":{"code":[["bread",3]]},"params":{"code":[["bread",3]]},"fn":{"code":[["bread",3]]},"delay":0,"duration":0});
export const t5_0 = directive(5, {"ref":{"code":[["bread",4],["bread",5]]},"params":{"code":[["bread",4],["bread",5]]},"fn":{"code":[["bread",4],["bread",5]]},"delay":0,"duration":0});
export const t6_0 = directive(6, {"ref":{"code":[["bread",5]]},"params":{"code":[["bread",5]]},"fn":{"code":[["bread",5]]},"delay":10,"duration":40});
export const t7_0 = directive(7, {"ref":{"code":[["bread",6]]},"params":{"code":[["bread",6]]},"fn":{"code":[["bread",6]]},"delay":0,"duration":0});
export const t8_0 = directive(8, {"ref":{"code":[["bread",7]]},"params":{"code":[["bread",7]]},"fn":{"code":[["bread",7]]},"delay":0,"duration":0});
export const t9_0 = directive(9, {"ref":{"code":[["bread",8],["bread",7]]},"params":{"code":[["bread",8],["bread",7]]},"fn":{"code":[["bread",8],["bread",7]]},"delay":0,"duration":0});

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
