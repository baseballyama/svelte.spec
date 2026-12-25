<script module>
	export let x = $state({ n: 1 });
	export const set = () => {
		x += 2;
	};
</script>
