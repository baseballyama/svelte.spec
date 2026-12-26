export const state = $state({ s: "x8", t: "o1", b: true, c: true, l: ["i5","i2","i3","i4"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
