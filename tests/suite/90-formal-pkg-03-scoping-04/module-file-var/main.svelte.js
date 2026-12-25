if (globalThis.x) {
	var store = 1;
}

export const read = () => [store, $store];
