<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<p>t</p>{:else}{#if on}{#if off}t<p class="c">t</p>{:else}t{/if}{#each [1] as _}<section class="c">t</section><section>t</section>{/each}{:else}<i>t</i><p class="a">t</p>{/if}{/if}<Child><i class="c" slot="x">t</i><i class="a">t</i></Child><div><section>t</section><Child>t{#each [1] as _}t<i class="a">t</i>{:else}t{/each}<div>t</div><p class="c" slot="x">t</p></Child></div><p>t</p><i class="probe"></i>

<style>
	section {
		~ i {
			border-top-style: dotted;
		}
	}
	div {
		~ .a {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
