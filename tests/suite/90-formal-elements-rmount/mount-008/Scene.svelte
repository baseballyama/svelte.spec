<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("hi");
	export function set(v) {
		s = v;
	}
</script>

<ns:Leaf k="hi" data-x={s}>{"b"}<item><ns:leaf>b</ns:leaf></item><box id={s}><ns:leaf k="x1" id="hi"></ns:leaf></box></ns:Leaf>
