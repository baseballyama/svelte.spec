export const state = $state({ s: "m7", t: "k9", b: true, c: true, l: ["i5","i4"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
