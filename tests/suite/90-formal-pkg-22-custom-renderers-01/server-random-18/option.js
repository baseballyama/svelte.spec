const results = [
	['/main.svelte', null],
	['/C1.svelte', null],
	['/C2.svelte', 1],
	['/C3.svelte', null],
	['/C4.svelte', "./gl.js"],
	['/C5.svelte', 1]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
