{let a = $state(0), b = $derived(a * 2)}
{let c = $state(0)}
{let d = $derived(c * 2)}
{let e = $state(0), f = e}
{a}{b}{c}{d}{e}{f}
<button onclick={() => console.log(a)}>a</button>
