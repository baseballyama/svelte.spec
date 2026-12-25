<script>
	let { ...rest } = $props();
	export class C {
		x = rest.$$x;
	}
</script>
