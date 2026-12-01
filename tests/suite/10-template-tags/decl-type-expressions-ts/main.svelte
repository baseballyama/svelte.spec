<script lang="ts">
	let type = $state('all');
	let foo = {};
</script>

{type}{type && foo}{type === 'all' ? 1 : 2}{type + 1}{type in foo}
