const results = [
	['/kit/C1.svelte', null],
	['/a/b/C2.svelte', null],
	['/kit/C5.svelte', 1],
	['/kit/C6.svelte', null],
	['/main.svelte', null],
	['/a/C3.svelte', "../gl.js"],
	['/C4.svelte', null]
];

/** The renderer module of a component, by its filename */
export function customRenderer({ filename }) {
	const row = results.find(([end]) => ('/' + filename.replaceAll('\\', '/')).endsWith(end));
	return row ? row[1] : undefined;
}
