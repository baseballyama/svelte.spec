/** Code outside of the components that calls what it gets. */
export function callIt(value) {
	value();
}

export const flags = $state({ g0: false, g1: false });
