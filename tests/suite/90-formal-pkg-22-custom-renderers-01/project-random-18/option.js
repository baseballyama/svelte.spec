const results = [
	['/kit2/sub/C2.svelte', "kit2-package/gl"],
	['/kit2/sub/C3.svelte', "../../kit/gl.js"],
	['/kit2/sub/C4.svelte', null],
	['/kit/C1.svelte', undefined],
	['/main.svelte', null]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
