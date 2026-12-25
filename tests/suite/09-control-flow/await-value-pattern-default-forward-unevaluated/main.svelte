<p>{#await { a: 1, b: 5, c: 2 } then { a, b = c, c }}{a}{b}{c}{/await}</p>
<p>{#await { a: 1, c: 2 } then { a, b = () => c, c }}{a}{b()}{c}{/await}</p>
