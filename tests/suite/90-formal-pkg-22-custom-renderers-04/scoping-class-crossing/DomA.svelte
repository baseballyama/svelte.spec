<script>
	import CusB from './CusB.svelte';
	let { c, children } = $props();
</script>
<box class={c}></box><i></i>{@render children()}<CusB {c} />
<style>box { x: y } b { x: z }</style>
