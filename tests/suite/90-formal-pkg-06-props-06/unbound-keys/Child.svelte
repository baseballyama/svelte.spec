<script>
	let { value = $bindable() } = $props();
	$effect(() => { console.log([1, value.list[1] ?? 'undefined']); });
	$effect(() => { console.log([5, Object.keys(value.o).join()]); });
	$effect(() => { console.log([6, Object.keys(value.list).join()]); });
	$effect(() => { console.log([7, value.list.length ?? 'undefined']); });

	export const ops = { 0: () => { value.o.m = 1; }, 1: () => { value.o["m"] = 1; }, 2: () => { value.list[3] = 4; }, 3: () => { value.list.length = 1; }, 4: () => { value.list.length = 1; } };
	export const now = () => value.list[1];
</script>
