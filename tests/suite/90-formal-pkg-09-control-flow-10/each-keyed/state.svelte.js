/** A transition. @param {Element} _ @param {{ duration?: number }} [options] */
export const t = (_, { duration = 100000 } = {}) => ({ duration });

export class State {
	v0 = $state.raw(/** @type {any} */ ([[1, 'a'], [2, 'b'], [3, 'c'], [4, 'd']]));
	v1 = $state.raw(/** @type {any} */ (true));

	/** The starts of transitions. @type {[string, Element][]} */
	starts = [];

	/** Logs a transition event. @param {any} e */
	log = (e) => {
		this.starts.push([e.type.replace('start', ''), e.target]);
	};
}
