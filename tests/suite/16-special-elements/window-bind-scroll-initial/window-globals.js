// The conformance environment exposes only the own properties of the jsdom window as globals.
// In a browser, `addEventListener` and `removeEventListener` are also globals (inherited by
// the global object); bind:scrollX and bind:scrollY rely on them.
if (typeof globalThis.addEventListener !== 'function') {
	globalThis.addEventListener = (...args) => window.addEventListener(...args);
	globalThis.removeEventListener = (...args) => window.removeEventListener(...args);
}
