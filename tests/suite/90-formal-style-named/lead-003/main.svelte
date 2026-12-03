<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}{#if on}{#if on}<i>t</i>{/if}{/if}{/if}<Child><i>t</i><b slot="x">t</b><i class="a">t</i><p class="c">t</p></Child>{#if on}<section class="c">{#each [] as _}tt{/each}</section>t{:else}<div><i class="c">t</i></div><p>t</p>{/if}<div>t<section class="c">t</section><p>t</p></div><i class="probe"></i>

<style>
	:global(body) .c + .c + div {
		border-top-style: dotted;
	}
	:root section + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
