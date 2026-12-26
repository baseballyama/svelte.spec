{#snippet f(a = b, { b })}<i>{#if a || true}{b}{/if}</i>{/snippet}{@render f(undefined, { b: 3 })}
