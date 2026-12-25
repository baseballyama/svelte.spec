const results = [
	['/a/View.svelte', "./gl.js"],
	['/b/View.svelte', "../a/other.js"],
	['/main.svelte', null],
	['/Null.svelte', "./missing.js"],
	['/Own.svelte', 1]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
