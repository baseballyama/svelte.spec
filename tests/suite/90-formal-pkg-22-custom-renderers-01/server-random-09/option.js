const results = [
	['/main.svelte', null],
	['/C1.svelte', null],
	['/C2.svelte', 1],
	['/C3.svelte', "./gl.js"],
	['/C4.svelte', "./gl.js"]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
