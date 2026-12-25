{let v = $state.raw(1)}
{$inspect(v)}
<p title={$inspect(v)}></p>
{#if v}{$inspect(v)}{/if}
<button onclick={() => (v = 2)}>{v}</button>
