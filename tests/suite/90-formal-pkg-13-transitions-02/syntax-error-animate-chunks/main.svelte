<script>
	const p = {};
	function f() {
		return {};
	}
	const t = { f, 'my-fn': { g: f } };
	const tag = 'li';
	const xs = [1];
</script>

{#each xs as x (x)}<p animate:f="{p}{p}"></p>{/each}
