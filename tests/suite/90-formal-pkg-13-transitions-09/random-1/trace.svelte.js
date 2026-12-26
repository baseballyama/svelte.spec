/**
 * A linear transition that records its progress in the element, for the directive `i` of it.
 * @param {any} node @param {{ i: number, dur: number }} options
 */
export const t = (node, { i, dur }) => {
	node.positions ??= {};
	return {
		duration: dur,
		tick: (/** @type {number} */ x) => {
			node.positions[i] = x * dur;
		}
	};
};

export class State {
	/** The starts of transitions. @type {string[]} */
	starts = [];
	/** What the teardown functions have read. @type {string[]} */
	teardowns = [];
	/** @type {((value: any) => void) | undefined} */
	resolve;
	/** @type {((error: any) => void) | undefined} */
	reject;
	v0 = $state.raw([1]);
	v1 = $state.raw([1]);
	v2 = $state.raw([1]);
	v3 = $state.raw([1,2,3]);
	v4 = $state.raw([1]);
	v5 = $state.raw([1]);
	v6 = $state.raw([1]);
	d4_3 = $derived([this.v4, this.v3].flat());
	d4_6 = $derived([this.v4, this.v6].flat());
	d0_2 = $derived([this.v0, this.v2].flat());
	d2_4 = $derived([this.v2, this.v4].flat());
	d6_2 = $derived([this.v6, this.v2].flat());
	d0_6 = $derived([this.v0, this.v6].flat());
	d3_2 = $derived([this.v3, this.v2].flat());
	d4_4 = $derived([this.v4, this.v4].flat());

	/** Logs a transition event. @param {any} e */
	start = (e) => {
		this.starts.push(`${e.type.replace('start', '')} ${e.target.dataset.l}`);
	};

	/** @param {string} label @param {number[]} value */
	teardown(label, value) {
		this.teardowns.push(`${label} [${value.join(', ')}]`);
	}

	/** Writes variables; the value of a promise is [] pending, [1] fulfilled, [2] rejected. @param {[number, number[]][]} values */
	write(values) {
		for (const [n, v] of values) {
			if (![].includes(n)) /** @type {any} */ (this)['v' + n] = v;
			else if (v.length === 0)
				/** @type {any} */ (this)['v' + n] = new Promise((resolve, reject) => {
					this.resolve = resolve;
					this.reject = reject;
				});
			else if (v[0] === 1) this.resolve?.('value');
			else this.reject?.('error');
		}
	}
}
