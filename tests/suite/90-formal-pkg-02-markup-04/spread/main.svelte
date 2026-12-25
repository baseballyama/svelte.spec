<script>
	import Child from './Child.svelte';
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<p {...o}></p><p { ...o } title="U"></p><p title="U" {
	...o
}></p><p {...{ a: '}' }}{...yes ? { b: '{' } : {}}{.../* } */ { c: '...' }}></p><Child {...o} { ...{ title: 'V' } }/>
