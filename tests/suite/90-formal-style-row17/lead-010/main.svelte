<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p slot="x">t</p>{#if off}{#if off}t{/if}{/if}</Child><Child><p slot="x">t</p><p>t</p>{#each [1,2] as _}{#each [1,2] as _}t{:else}<section class="a">t</section>{/each}{/each}</Child>t{#each [] as _}<i class="c">t</i>{/each}<i class="probe"></i>

<style>
	p {
		+ p {
			border-top-style: dotted;
		}
	}
	.a {
		> p {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
