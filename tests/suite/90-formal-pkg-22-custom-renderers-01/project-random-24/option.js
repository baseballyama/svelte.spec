const results = [
	['/kit2/sub/C1.svelte', "../../a/b/gl.js"],
	['/kit/C2.svelte', "./missing.js"],
	['/kit/C5.svelte', null],
	['/main.svelte', null],
	['/a/C3.svelte', 1],
	['/a/C4.svelte', 1],
	['/a/C6.svelte', "./missing.js"]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
