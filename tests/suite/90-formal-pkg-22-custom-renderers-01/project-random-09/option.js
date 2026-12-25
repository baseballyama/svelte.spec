const results = [
	['/kit2/sub/C1.svelte', "../../a/b/gl.js"],
	['/kit/C3.svelte', null],
	['/main.svelte', null],
	['/a/C2.svelte', "../gl.js"]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
