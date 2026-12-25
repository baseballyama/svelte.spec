<script>
	export const s = $state({});
	s.list = [];
	s.list.push(1);
</script>

<button onclick={() => s.list.pop()}>a</button>
