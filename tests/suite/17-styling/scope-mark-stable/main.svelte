<script>
	let cls = $state('a');
	let attrs = $state({ class: 'a' });
	let on = $state(false);
</script>

<button onclick={() => { cls = 'b'; attrs = { class: 'b' }; on = true; }}>change</button>
<p class={cls}>p</p>
<span {...attrs}>span</span>
<em class:b={on}>em</em>

<style>
p, span, em { color: red; }
.b { font-weight: bold; }
</style>
