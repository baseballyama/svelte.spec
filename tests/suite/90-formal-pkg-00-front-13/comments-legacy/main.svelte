<!-- svelte-ignore foo avoid-is -->
<p is="a-b" className="a"></p>
<slot></slot>
{#if 1}<svelte:self />{/if}
<button on:click>a</button>
