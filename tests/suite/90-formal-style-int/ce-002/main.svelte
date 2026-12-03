<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#if on}<x-el><section>t</section>t<p class="a">t</p></x-el>{:else}<i>t</i><div>t</div>{/if}<div><p class="a">t</p>{#if on}t{/if}<p>t</p></div>{:else}{#if on}t{:else}<x-el>t<p>t</p>t</x-el>{/if}<p class="a">t</p>{/if}<x-el>{#each [1,2] as _}{#if off}<span slot="y">t</span><p slot="x">t</p>{/if}{:else}<i class="b" slot="y">t</i>{/each}<i class="a" slot="y">t</i></x-el><div><section>t</section>{#if on}<x-el><p class="b">t</p><i>t</i></x-el>{/if}</div><x-el><section>{#if on}<p class="b">t</p>{:else}t{/if}<section slot="x">t</section>{#if off}<span>t</span><div class="a" slot="y">t</div>{:else}t{/if}</section><div class="a" slot="y">{#if on}<div>t</div>{:else}t{/if}</div></x-el><i class="probe"></i>

<style>
	i + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
