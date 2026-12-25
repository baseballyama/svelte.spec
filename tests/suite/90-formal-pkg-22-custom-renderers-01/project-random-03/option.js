const results = [
	['/a/b/C1.svelte', null],
	['/a/b/C3.svelte', "../../kit2/gl.js"],
	['/a/b/C5.svelte', "../../kit2/gl.js"],
	['/main.svelte', null],
	['/a/C2.svelte', 1],
	['/C4.svelte', null]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
