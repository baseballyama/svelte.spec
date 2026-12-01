<script lang="ts">
	let list = $state([{}, { a: 2 }]);
</script>

<p>{#each list as { a = 1 }}{a}{/each}</p>
