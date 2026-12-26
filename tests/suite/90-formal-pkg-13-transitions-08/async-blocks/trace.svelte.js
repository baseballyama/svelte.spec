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
	/** The promise that content waits for. @type {Promise<string>} */
	p0;
	v1 = $state.raw([1]);
	v2 = $state.raw([1]);
	v3 = $state.raw([1,2]);
	v4 = $state.raw([1]);
	v5 = $state.raw([1]);

	/** @param {boolean} [settled] whether the promises have settled */
	constructor(settled = false) {
		this.p0 = settled ? Promise.resolve('ready') : this.promise();
	}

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
			if (![0].includes(n)) /** @type {any} */ (this)['v' + n] = v;
			else if (v.length === 0) /** @type {any} */ (this)['v' + n] = this.promise();
			else if (v[0] === 1) this.resolve?.('value');
			else this.reject?.('error');
		}
	}
}
