<script>
	import Show from './Show.svelte';
</script>

<Show><p slot="x">a</p></Show><Show> <p slot="x">a</p> <!-- a comment --> </Show><Show><p slot="x">a</p>b</Show><Show><p slot="default">a</p></Show>
