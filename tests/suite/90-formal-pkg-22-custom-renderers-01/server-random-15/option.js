const results = [
	['/main.svelte', 1],
	['/C1.svelte', null],
	['/C2.svelte', "./gl.js"],
	['/C3.svelte', 1],
	['/C4.svelte', 1]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
