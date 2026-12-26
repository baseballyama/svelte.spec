/** A transition. @param {Element} _ @param {{ duration?: number }} [options] */
export const t = (_, { duration = 100000 } = {}) => ({ duration });

export class State {
	v0 = $state.raw(/** @type {any} */ (3));
	v1 = $state.raw(/** @type {any} */ (1));
	v2 = $state.raw(/** @type {any} */ (3));
	v3 = $state.raw(/** @type {any} */ ([1, 2]));
	v4 = $state.raw(/** @type {any} */ ('c'));

	/** The starts of transitions. @type {[string, Element][]} */
	starts = [];

	/** Logs a transition event. @param {any} e */
	log = (e) => {
		this.starts.push([e.type.replace('start', ''), e.target]);
	};
}
