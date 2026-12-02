<script>
	import Wrap from './Wrap.svelte';
	let tag = 'div';
</script>

<Wrap {tag}><b>content</b></Wrap>
<button on:click={() => (tag = 'section')}>x</button>
