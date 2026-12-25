<script>
	let { ...rest } = $props();
	export const f = () => ([{ a: rest.$$x }] = [{ a: 1 }]);
</script>
