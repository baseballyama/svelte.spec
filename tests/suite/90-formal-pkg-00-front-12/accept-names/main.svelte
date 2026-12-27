<script>
	let { class: c, 'a-b': d } = $props();
	const each = 1, undefined_ = 2;
	function state() { let arguments_ = arguments; return arguments_; }
</script>

<my-element a:b="1" data-x={each}></my-element><p this="a">{c}{d}{state}{undefined_}</p>{@html '{#unless x}'}{'{:else}'} &#123;:else}
