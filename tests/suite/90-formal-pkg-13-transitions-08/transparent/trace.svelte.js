/** A transition. @param {Element} _ @param {{ duration?: number }} [options] */
export const t = (_, { duration = 1000 } = {}) => ({ duration });

/** The state of one instance of the component. */
export class State {
	/** The starts of transitions. @type {string[]} */
	starts = [];
	/** @type {((value: any) => void) | undefined} */
	resolve;
	/** @type {((error: any) => void) | undefined} */
	reject;
	v0 = $state.raw([1]);
	v1 = $state.raw([1]);
	v2 = $state.raw([1]);
	v3 = $state.raw([1]);
	v4 = $state.raw([]);
	v5 = $state.raw([1]);
	v6 = $state.raw([2]);
	v7 = $state.raw([1]);
	v8 = $state.raw([]);
	v9 = $state.raw([]);
	v10 = $state.raw([]);

	/** A promise that `write` settles. */
	promise() {
		return new Promise((resolve, reject) => {
			this.resolve = resolve;
			this.reject = reject;
		});
	}

	/** Logs a transition event. @param {any} e */
	log = (e) => {
		this.starts.push(`${e.type.replace('start', '')} ${e.target.dataset.l}`);
	};

	/** Writes variables; the value of a promise is [] pending, [1] fulfilled, [2] rejected. @param {[number, number[]][]} values */
	write(values) {
		for (const [n, v] of values) {
			if (![].includes(n)) /** @type {any} */ (this)['v' + n] = v;
			else if (v.length === 0) /** @type {any} */ (this)['v' + n] = this.promise();
			else if (v[0] === 1) this.resolve?.('value');
			else this.reject?.('error');
		}
	}
}
