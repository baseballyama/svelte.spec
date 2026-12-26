<script>
	import Ignore from './Ignore.svelte';
	import Use from './Use.svelte';
	let { onclick, onping } = $props();
</script>

<div id="a">
	<Ignore {onclick} />
	<Use {onclick} onping={() => { console.log("wrapped"); if (typeof onping === 'function') onping(); }} />
</div>
