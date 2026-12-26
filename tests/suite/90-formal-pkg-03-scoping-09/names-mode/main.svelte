<script lang="ts">
	export let a: number = 1;
	let b: typeof $state | typeof $props | undefined;
	function f<T extends typeof $derived>() {}
</script>

{a}{b}
