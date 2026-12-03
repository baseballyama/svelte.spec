<script>
	import Child from './Child.svelte';
</script>

<p class="own">own</p>
<Child />

<style>
@keyframes fade { from { opacity: 0; } }
.own { animation-name: fade; }
:global {
	.g { animation: 1s fade; }
}
</style>
