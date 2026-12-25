const results = [
	['/main.svelte', null],
	['/C1.svelte', "./gl.js"],
	['/C2.svelte', "./gl.js"],
	['/C3.svelte', "./gl.js"],
	['/C4.svelte', "./gl.js"],
	['/C5.svelte', null]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
