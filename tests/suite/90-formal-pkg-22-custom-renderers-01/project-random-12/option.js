const results = [
	['/a/b/C1.svelte', "../other.js"],
	['/kit/C2.svelte', null],
	['/main.svelte', null],
	['/a/C3.svelte', "../kit2/gl.js"]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
