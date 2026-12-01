<svelte:options customRenderer="./renderer.js" />
<script>
	const fn = () => {};
	const obj = { a: 1 };
	export { fn, obj };
</script>
<box num={1} arr={[1, 2]} {obj} {fn} yes={true} no={false} zero={0} str={'s'} big={10n}></box>
