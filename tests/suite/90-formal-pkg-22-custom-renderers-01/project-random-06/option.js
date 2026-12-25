const results = [
	['/a/b/C2.svelte', "./gl.js"],
	['/main.svelte', null],
	['/C1.svelte', "./missing.js"],
	['/C3.svelte', null],
	['/C4.svelte', undefined]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
