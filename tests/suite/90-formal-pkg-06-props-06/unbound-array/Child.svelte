<script>
	let { value = $bindable() } = $props();
	$effect(() => { console.log([1, value.list[1] ?? 'undefined']); });
	$effect(() => { console.log([3, value.list.length ?? 'undefined']); });

	export const ops = { 0: () => { value.list[1] = 5; }, 1: () => { value.list[2] = 6; }, 2: () => { value.list.length = 1; } };
	export const now = () => value.list[1];
</script>
