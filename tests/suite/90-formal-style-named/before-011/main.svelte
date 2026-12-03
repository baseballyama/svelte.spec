<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><div>t</div><p class="a">t</p><b slot="x">t</b></Child><i class="c">t</i>{#if on}{#if off}{#if on}t{:else}t{/if}{:else}<i>t</i>{#if on}t{:else}t{/if}{/if}<div class="c"><Child>t<b slot="x">t</b>t<span>t</span></Child><Child><b slot="x">t</b>t</Child></div>{:else}{#each [] as _}t{:else}<p class="a">t</p>{/each}{/if}<section>t</section><i class="probe"></i>

<style>
	b + span + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
