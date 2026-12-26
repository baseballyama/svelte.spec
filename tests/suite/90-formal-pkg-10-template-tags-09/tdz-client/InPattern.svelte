{#snippet f({ x: [a = b] = [] } = {}, b = 4)}<i>{#if a || true}{b}{/if}</i>{/snippet}{@render f()}
